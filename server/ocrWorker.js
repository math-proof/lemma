import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
import {parentPort} from 'node:worker_threads';

const dir = path.resolve(process.env.OCR_MODEL_DIR || fileURLToPath(new URL('../tmp/ocr-release/', import.meta.url)));
const require = createRequire(path.join(dir, 'package.json'));
const {PNG} = require('pngjs');
const jpeg = require('jpeg-js');
const ort = require('onnxruntime-node');
const {Tokenizer} = require('@huggingface/tokenizers');

const json = name => JSON.parse(fs.readFileSync(path.join(dir, name), 'utf8'));
const {prompt} = json('baseline.json');
const tokenizer = new Tokenizer(json('tokenizer.json'), json('tokenizer_config.json'));
const load = name => ort.InferenceSession.create(path.join(dir, 'int8', name+'.onnx'), {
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

parentPort.on('message', async bytes => {
  const start = performance.now();
  let image;
  try {
    image = pixels(Buffer.from(bytes.buffer, bytes.byteOffset, bytes.byteLength));
  } catch {
    return parentPort.postMessage({status: 400});
  }
  try {
    const result = await infer(image, 512);
    parentPort.postMessage({status: 200, ...result, seconds: Math.round(performance.now() - start) / 1000});
  } catch (error) {
    console.error('[ocr]', error.message);
    parentPort.postMessage({status: 500});
  }
});
