import fs from 'node:fs';
import os from 'node:os';
import {createHash} from 'node:crypto';
const base='http://127.0.0.1:8765';
const report={
  date:new Date(), system:fs.readFileSync('/etc/os-release','utf8').match(/^PRETTY_NAME=(.*)$/m)[1],
  kernel:os.release(),cpu:os.cpus()[0].model,cores:os.cpus().length,node:process.version,
  glibc:process.report.getReport().header.glibcVersionRuntime,
  manifest:createHash('sha256').update(fs.readFileSync('SHA256SUMS')).digest('hex'),
  threads:2,limit:128,cases:[]
};
for(const ref of JSON.parse(fs.readFileSync('baseline.json')).cases){
  const body=fs.readFileSync(ref.f);
  const samples=[];
  for(let i=0;i<4;i++){
    const start=performance.now();
    const res=await fetch(base+'/ocr',{method:'POST',headers:{'Content-Type':'image/png','X-Token-Limit':'128'},body});
    if(!res.ok)throw Error(await res.text());
    const output=await res.json();
    samples.push({...output,elapsedMs:Math.round(performance.now()-start)});
  }
  const median=key=>samples.slice(1).map(r=>r[key]).sort((a,b)=>a-b)[1];
  const entry={file:ref.f,medianSeconds:median('seconds'),medianMs:median('elapsedMs'),
    match:samples.every(s=>s.latex===ref.text.replace(/^\s*\$\$|\$\$\s*$/g,'').trim()),samples};
  report.cases.push(entry);
  console.error(entry.file,entry.medianSeconds,entry.match,samples.at(-1).tokens,samples.at(-1).truncated);
}
report.health=await (await fetch(base+'/health')).json();
console.log(JSON.stringify(report,null,2));
