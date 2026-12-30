import fs from 'node:fs';
import http from 'node:http';
import {PNG} from 'pngjs';
import jpeg from 'jpeg-js';
import * as ort from 'onnxruntime-node';
import {Tokenizer} from '@huggingface/tokenizers';

const json = name => JSON.parse(fs.readFileSync(name, 'utf8'));
const {prompt} = json('baseline.json');
const tokenizer = new Tokenizer(json('tokenizer.json'), json('tokenizer_config.json'));
const load = name => ort.InferenceSession.create('int8/'+name+'.onnx', {
  executionProviders:['cpu'], intraOpNumThreads:2, interOpNumThreads:1, enableCpuMemArena:false
});
const encoder = await load('encoder');
const decoder = await load('decoder');
const tensor = (shape, data=new Float32Array()) => new ort.Tensor('float32',data,shape);

function pixels(buf) {
  let image;
  if (buf[0] === 137) {
    if (buf.readUInt32BE(16)*buf.readUInt32BE(20)>4000000) throw Error('oversize');
    image = PNG.sync.read(buf);
  } else image = jpeg.decode(buf,{maxResolutionInMP:4,maxMemoryUsageInMB:96});
  const {width:w,height:h,data} = image;
  const scale = Math.min(1,1024/w,1024/h,Math.sqrt(220000/(w*h)));
  const width = Math.ceil(w*scale/32)*32, height = Math.ceil(h*scale/32)*32;
  const plane = width*height;
  const x = new Float32Array(3*plane).fill(1);
  for (let i=0;i<h*scale;i++) for (let j=0;j<w*scale;j++) {
    const k = 4*(Math.floor(i/scale)*w+Math.floor(j/scale));
    for (let c=0;c<3;c++) {
      const value = 255-(255-data[k+c])*data[k+3]/255;
      x[c*plane+i*width+j]=(Math.fround(value/255)-.5)*2;
    }
  }
  return tensor([1,3,height,width],x);
}

async function infer(image,limit) {
  const inputs=await encoder.run({image});
  for(let j=0;j<24;j++) inputs['p'+j]=tensor([1,2,0,128]);
  const ids=[];
  let next=prompt;
  while(ids.length<limit) {
    inputs.ids=new ort.Tensor('int64',BigInt64Array.from(next,BigInt),[1,next.length]);
    const out=await decoder.run(inputs);
    const logits=out.logits.data;
    let best=0;
    for(let k=1;k<67839;k++) if(logits[k]>logits[best]) best=k;
    ids.push(best);
    if(best===2) break;
    next=[best];
    inputs.visual=tensor([1,0,1024]);
    for(let j=0;j<24;j++) inputs['p'+j]=out['k'+j];
  }
  const text=tokenizer.decode(ids,{skip_special_tokens:true});
  return {latex:text.replace(/^\s*\$\$|\$\$\s*$/g,'').trim(),tokens:ids.length,truncated:ids.at(-1)!==2};
}

let busy=false;
const server=http.createServer(async(req,res)=>{
  const reply=(status,value)=>{res.writeHead(status,{'Content-Type':'application/json'});res.end(JSON.stringify(value))};
  const {host,origin}=req.headers;
  if (!/^(localhost|127\.0\.0\.1)(:\d+)?$/.test(host) || (origin && origin!=='http://'+host))
    return reply(403,{detail:'Local access only'});
  if(req.method==='GET'){
    if(req.url==='/health') return reply(200,{ready:true,busy,peakKiB:process.resourceUsage().maxRSS});
    const file=({'/':'index.html','/example':'example.jpg'})[req.url] ??
      (/^\/katex\/(katex\.min\.(js|css)|fonts\/[\w.-]+\.woff2?)$/.test(req.url)
        ? 'node_modules/katex/dist/'+req.url.slice(7) : null);
    if(typeof file!=='string'||!fs.existsSync(file)) return reply(404,{});
    res.setHeader('Content-Type',({html:'text/html',jpg:'image/jpeg',js:'text/javascript',css:'text/css'})[file.split('.').pop()]||'application/octet-stream');
    return fs.createReadStream(file).pipe(res);
  }
  if(req.method!=='POST'||req.url!=='/ocr') return reply(404,{});
  if(busy) return reply(429,{detail:'OCR busy'});
  busy=true;
  try {
    const chunks=[];
    let size=0;
    for await(const chunk of req){
      size+=chunk.length;
      if(size>10485760) return reply(413,{detail:'Image exceeds 10 MiB'});
      chunks.push(chunk);
    }
    const start=performance.now();
    let image;
    try {image=pixels(Buffer.concat(chunks))}
    catch {return reply(400,{detail:'Use PNG or JPEG up to 4 megapixels'})}
    const result=await infer(image,req.headers['x-token-limit']==='128'?128:512);
    reply(200,{...result,seconds:Math.round(performance.now()-start)/1000});
  } catch(e) {
    console.error(e.message);
    reply(500,{detail:'Inference failed'});
  } finally {busy=false}
});
server.requestTimeout=15000;
server.listen(Number(process.env.OCR_PORT || 8765),'127.0.0.1');
