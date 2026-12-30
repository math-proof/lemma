// Plan from working-tree bytes (including untracked files), never from HEAD.
import fs from 'node:fs';
import path from 'node:path';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';

const [dir, modes, dryFlag, fullFlag, destination] = process.argv.slice(2);
const dry = dryFlag === '1', full = fullFlag === '1';
const selected = new Set(modes.split(','));
const enabled = scope => selected.has('auto') || selected.has(scope);
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const stateFile = path.join(dir, 'files.json');
const pending = path.join(dir, 'pending.json');
const read = file => fs.existsSync(file) ? JSON.parse(fs.readFileSync(file,'utf8')) : {};
const state = read(stateFile), dirty = read(pending);
const old = state.files ?? {};
const next = {...old};
const safe = f => !f.endsWith('.echo.lean') && !path.isAbsolute(f) && !f.split('/').some(p =>
  !p || p.startsWith('.') || /^(node_modules|tmp|__pycache__|AGENTS\.md|id_rsa|credentials|secrets?)(\.|$)/i.test(p) ||
  /\.(env|pem|p12|pfx|key|log|bak|test\.m?js)(\.|$)/i.test(p));
const packages = ['package.json','package-lock.json'];
const model = 'assets/ocr/';
const workerFiles = ['server/ocr.js','server/ocrWorker.js'];
const ocr = enabled('ocr') && (selected.has('ocr') || fs.existsSync(model));
if (!ocr && enabled('ocr') && state.ocrWorker) throw Error('Missing OCR snapshot. Run bash scripts/stageOcr.sh');
const leanRoots = 'Abbrev Class Def Inductive Initialize Instance Lemma Macro Notation Structure Syntax Theorem'.split(' ');
const inScope = f =>
  (selected.has('lean') && f.endsWith('.lean') && (f==='Lemma.lean' || leanRoots.includes(f.split('/')[0]))) ? true :
  f.startsWith('patch/ocr/') ? false :
  f.startsWith(model) ? ocr :
  (ocr && workerFiles.includes(f)) ||
  (enabled('md') && f.startsWith('md/')) ||
  (enabled('vue') && /^(client\/|dist\/vue\/|vite\.config\.js$)/.test(f)) ||
  (enabled('server') && (/^server\//.test(f) || packages.includes(f))) ||
  (enabled('auto') && /^(Abbrev|Class|Def|Inductive|Initialize|Instance|Lemma|Macro|Notation|Structure|Syntax|Theorem|models|patch|scripts)\/|^(Lemma\.lean|README\.md|lake-manifest\.json|lakefile\.toml|lean-toolchain)$/.test(f));
const roots = enabled('auto') ? ['.'] : [
  ...(selected.has('lean') ? [...leanRoots,'Lemma.lean'] : []),
  ...(ocr ? workerFiles : []),
  ...(enabled('md') ? ['md'] : []),
  ...(enabled('vue') || enabled('server') ? ['client','server','scripts',...packages,'vite.config.js'] : [])
];
const files = new Map();
function hash(f) {
  const stat = fs.lstatSync(f,{throwIfNoEntry:false});
  if (!stat?.isFile()) return;
  if (fs.realpathSync(f) !== path.resolve(f)) throw Error('Symlink in deployment path: '+f);
  const value = sha(fs.readFileSync(f)) + ':' + (stat.mode & 0o111);
  files.set(f,value);
}
const names = execFileSync('git',['ls-files','--cached','--others','--exclude-standard','-z','--',...roots],
  {encoding:'utf8',maxBuffer:64*1024*1024}).split('\0');
for (const f of names) if (safe(f) && (inScope(f) || /^(client|server|scripts)\/.*\.(m?js|json)$/.test(f) || packages.includes(f))) {
  hash(f);
}
function dist() {
  for (const f of files.keys()) if (f.startsWith('dist/vue/')) files.delete(f);
  if (fs.existsSync('dist/vue')) for(const f of fs.readdirSync('dist/vue',{recursive:true}))
    if (safe('dist/vue/'+f)) hash('dist/vue/'+f);
}
function digest(paths) {
  return sha(JSON.stringify([...paths].sort().map(f=>[f,files.get(f)])));
}
// Follow relative JS imports across directory boundaries. Keep independent
// action hashes even where two plans refer to the same physical source.
function inputs(initial) {
  const seen = new Set(initial);
  for (const f of seen) {
    if (!/\.(m?js|vue)$/.test(f) || !files.has(f)) continue;
    const src = fs.readFileSync(f,'utf8');
    for (const [,rel] of src.matchAll(/(?:\bfrom\s*|\bimport\s*(?:\(\s*)?|\brequire\(\s*)["'](\.[^"']+)["']/g)) {
      const dep = path.normalize(path.join(path.dirname(f),rel));
      for (const candidate of [dep,dep+'.js',dep+'/index.js']) if (files.has(candidate)) seen.add(candidate);
    }
  }
  return seen;
}
const previousDependencies = new Set(state.serverFiles ?? []);
const restartFiles = new Set();
const flags = {};
if (ocr) {
  const runtime = fs.readFileSync('scripts/ocrRuntime.txt','utf8').trim().split(/\r?\n/);
  const buffer = Buffer.allocUnsafe(1024 * 1024);
  if (fs.lstatSync(model.slice(0,-1)).isSymbolicLink()) throw Error('Unexpected model symlink');
  for (const name of runtime) {
    const f = model + name;
    if (!safe(name) || !fs.lstatSync(f).isFile() ||
        fs.realpathSync(f) !== path.join(fs.realpathSync('assets'),'ocr',name)) throw Error('Invalid model file '+f);
    const hash = createHash('sha256');
    const fd = fs.openSync(f,'r');
    try {
      if (!fs.fstatSync(fd).size) throw Error('Empty model file '+f);
      for (let n; (n = fs.readSync(fd,buffer)) > 0;) hash.update(buffer.subarray(0,n));
    } finally { fs.closeSync(fd); }
    files.set(f,hash.digest('hex'));
  }
  for (const f of workerFiles) if (!files.has(f)) throw Error('Missing '+f);
  const snapshot = digest([...workerFiles,...runtime.map(f=>model+f)]);
  flags.ocr = full || !!dirty.ocr || state.ocrWorker !== snapshot;
  if (flags.ocr) console.log('check embedded OCR dependencies and model path');
  state.ocrWorker = snapshot;
}
if (enabled('vue')) {
  dist();
  const bundle = () => digest([...files.keys()].filter(f=>f.startsWith('dist/vue/')));
  const vue = digest(inputs([...files.keys()].filter(f=>f.startsWith('client/') || f==='vite.config.js' || packages.includes(f))));
  if (full || state.vue !== vue || state.bundle !== bundle() || !files.has('dist/vue/pages.js') || !files.has('dist/vue/codemirror.js')) {
    console.log('build Vue bundle');
    if (!dry) {
      execFileSync('npm',['run','build:vue'],{stdio:'inherit'});
      for (const name of ['pages.js','codemirror.js']) if (!fs.statSync('dist/vue/'+name).size) throw Error('empty Vue output '+name);
      dist();
    }
  } else console.log('Vue unchanged');
  state.vue = vue;
  state.bundle = bundle();
}
if (enabled('server')) {
  const entries = [...files.keys()].filter(f=>f.startsWith('server/') || packages.includes(f));
  if (files.has('scripts/lemmaMove.js')) entries.push('scripts/lemmaMove.js');
  for (const f of inputs(entries)) restartFiles.add(f);
  for (const f of packages.concat('server/app.js')) if (!files.has(f)) throw Error('missing '+f);
  const server = digest(restartFiles), deps = digest(packages);
  flags.npm = full || dirty.npm || deps !== state.deps;
  flags.restart = full || dirty.restart || flags.npm || server !== state.server;
  state.server = server;
  state.deps = deps;
  state.serverFiles = [...restartFiles];
}
const upload=[], remove=[];
for (const f of new Set([...files.keys(),...Object.keys(old),...Object.keys(dirty.files ?? {})])) {
  if (!safe(f) || !(inScope(f) || restartFiles.has(f) || (enabled('server') && previousDependencies.has(f)))) continue;
  if (files.has(f)) {
    next[f]=files.get(f);
    if (full || dirty.files?.[f] || old[f]!==next[f]) upload.push(f);
  } else if (old[f] || dirty.files?.[f]) {
    delete next[f];
    remove.push(f);
  }
}

console.log('rsync',upload.length,'candidates,',remove.length,'removals');
if (dry) for(const f of remove) console.log('would remove',JSON.stringify(f));
if (!dry) {
  const touched = {...dirty.files};
  for(const f of [...upload,...remove]) touched[f]=true;
  fs.writeFileSync(pending+'.tmp',JSON.stringify({files:touched,npm:dirty.npm || flags.npm,restart:dirty.restart || flags.restart,ocr:dirty.ocr || flags.ocr}));
  fs.renameSync(pending+'.tmp',pending);
}
function sync(list, root, options, subdir='') {
  execFileSync('rsync',[...options,'--from0','--files-from=-','--itemize-changes',
    ...(dry ? ['--dry-run'] : []),root+'/',destination+':github/lean/'+subdir],
    {input:list.join('\0')+'\0',stdio:['pipe','inherit','inherit']});
}
const regular = upload.filter(f=>!f.startsWith(model));
const assets = upload.filter(f=>f.startsWith(model)).map(f=>f.slice('assets/'.length));
if (regular.length) sync(regular,'.',['-tpz','--checksum']);
if (assets.length) sync(assets,fs.realpathSync('assets'),['-t','--checksum'],'assets/');

if (remove.length) {
  // rsync needs the missing file's parent to exist. Never read the working
  // tree for deletions: a replacement symlink must not become an upload.
  const empty = fs.mkdtempSync(path.join(dir,'empty-'));
  try {
    for (const f of remove) fs.mkdirSync(path.join(empty,path.dirname(f)),{recursive:true});
    sync(remove,empty,['--delete-missing-args']);
  } finally {
    fs.rmSync(empty,{recursive:true});
  }
}
if (flags.ocr) flags.restart = true;
if (enabled('server') || flags.ocr) {
  if(flags.npm) console.log('check production npm install');
  if(flags.restart) console.log('restart lemma-node');
  else console.log('server unchanged');
}
if (!dry) {
  for (const f of [...upload,...remove]) delete dirty.files?.[f];
  for (const f of Object.keys(dirty.files ?? {})) if (f.endsWith('.echo.lean')) delete dirty.files[f];
  if (enabled('server')) {delete dirty.npm; delete dirty.restart;}
  if (ocr) delete dirty.ocr;
  fs.writeFileSync(dir+'/pending.next',JSON.stringify(dirty));
  fs.writeFileSync(dir+'/files.next',JSON.stringify({...state,files:next}));
  fs.writeFileSync(dir+'/actions',Number(!!flags.npm)+' '+Number(!!flags.restart)+' '+Number(!!flags.ocr)+'\n');
}
