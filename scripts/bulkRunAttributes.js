import { Not, transformPrefix } from '../server/lean/moduleResolve.js';

function negate(value) {
  const tokens = value.split('.');
  if (tokens[1] === 'eq' || tokens[1] === 'ne') {
    tokens[1] = tokens[1] === 'eq' ? 'ne' : 'eq';
    return tokens.join('.');
  }
  if (tokens[1] === 'ou') {
    return [negate(tokens[0]), ...tokens.length > 2 ? [negate(tokens.slice(2).join('.'))] : []].join('.');
  }
  return Not(value);
}

function project(module, side) {
  const tokens = module.split('.');
  const of = tokens.includes('of') ? tokens.indexOf('of') : tokens.length;
  const et = tokens.slice(0, of).indexOf('et');
  let left, right, middle;
  if (et >= 2 && et + 1 < tokens.length) {
    const prefix = tokens.slice(0, et - 1);
    const suffix = tokens.slice(et + 2);
    left = [...prefix, tokens[et - 1], ...suffix].join('.');
    right = [...prefix, tokens[et + 1], ...suffix].join('.');
  } else {
    if (of < 3) return;
    const suffix = tokens.slice(of);
    right = [...tokens.slice(0, of - 2), tokens[of - 1], ...suffix].join('.');
    left = [...tokens.slice(0, of - (of >= 4 ? 2 : 1)), ...suffix].join('.');
    if (of >= 4) {
      middle = [...tokens.slice(0, of - 3), tokens[of - 2], ...suffix].join('.');
    }
  }
  if (side === 'left') return left === (middle || right) ? left + '.fst' : left;
  return left === right ? right + '.snd' : right;
}

function swapIs(tokens) {
  const of = tokens.indexOf('of');
  const before = of < 0 ? tokens : tokens.slice(0, of);
  const is = before.indexOf('is');
  return [tokens[0], ...before.slice(is + 1), 'is', ...before.slice(1, is),
    ...of < 0 ? [] : tokens.slice(of)].join('.');
}

function commute(module, index) {
  const tokens = module.split('.');
  if (tokens.includes('is')) {
    if (!index || tokens[2] !== 'is') return swapIs(tokens);
    [tokens[1], tokens[3]] = [tokens[3], tokens[1]];
    return tokens.join('.');
  }
  if (/^(eq|as|ne|lt|le|gt|ge)$/.test(tokens[2])) {
    [tokens[1], tokens[3]] = [tokens[3], tokens[1]];
    return tokens.join('.');
  }
  const of = tokens.indexOf('of');
  let bits = BigInt(index || 0);
  let changed = false;
  if (of >= 0 && of + 1 < tokens.length) {
    for (let i = of + 1; bits && i < tokens.length; i++, bits &= bits - 1n) {
      const flipped = transformPrefix(tokens[i]);
      changed ||= flipped !== tokens[i];
      tokens[i] = flipped;
    }
  } else {
    for (let i = tokens.length - 1; bits && i >= 0; i--, bits >>= 1n) {
      if (bits & 1n) {
        tokens[i] = transformPrefix(tokens[i]);
        changed = true;
      }
    }
  }
  const flipped = transformPrefix(tokens[1] ?? '');
  if (changed || flipped !== tokens[1]) {
    tokens[1] = flipped;
    return tokens.join('.');
  }
}

export function docstringGeneratedModules(source) {
  const names = [];
  const text = String(source ?? '');
  for (const match of text.matchAll(/\/--([\s\S]*?)-\//g)) {
    const body = match[1];
    const header = /^[ \t]*(?:attribute generated:|\| attributes \| lemma \|)[ \t]*$/m.exec(body);
    if (!header) continue;
    const tail = body.slice(header.index + header[0].length);
    for (const line of tail.split(/\r?\n/)) {
      const bullet = /^- \[[^\]]+\]\(\?lemma=([^\r\n]+)\)\s*$/.exec(line);
      if (bullet) {
        names.push(bullet[1].trim());
        continue;
      }
      const table = /^\|\s*([^|]+?)\s*\|\s*([^|]+?)\s*\|\s*$/.exec(line);
      if (!table) continue;
      const attr = table[1].trim();
      const name = table[2].trim();
      if (!attr || attr === 'attributes' || !name || name.startsWith(':')) continue;
      names.push(name);
    }
  }
  return [...new Set(names)];
}

export function declaresModuleName(source, module) {
  const text = String(source ?? '')
    .replace(/\/-[\s\S]*?-\//g, ' ')
    .replace(/--[^\n]*/g, ' ');
  const escape = value => String(value).replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  const keyword = '(?:lemma|theorem|def|abbrev|instance|opaque|axiom|structure|class|inductive)';
  if (new RegExp('\\b' + keyword + '\\s+' + escape(module) + '(?=\\s|:|$)', 'mu').test(text)) return true;
  const tail = String(module).split('.').at(-1) || '';
  return Boolean(tail) && new RegExp('\\b' + keyword + '\\s+' + escape(tail) + '(?=\\s|:|\\(|\\{|\\[|$)', 'mu').test(text);
}

export function syntheticModules(module, source, file, log = console.log) {
  const main = /\n@\[\s*path,\s*([^\]]+)\]/.exec(source);
  if (!main) return [];
  const attributes = main[1];
  const prefix = source.slice(0, main.index);
  const doc = prefix.endsWith('\n-/') ? prefix.slice(prefix.lastIndexOf('\n/--\n') + 1) : '';
  const constructorOrder = doc.includes('constructor order');
  const tokens = module.split('.');
  const is = /^([a-zA-Z0-9_]+)\.(.+)\.is\.(.+?)(?:\.of\.(.+))?$/.exec(module);
  const [, section, lhs, rhs, args] = is ?? [];
  const suffix = args ? '.' + args : '';
  const result = [];
  const emit = target => {
    if (target) result.push(target);
  };
  const comm = /(?:^|[^\p{L}\p{N}.])comm(?:\s+(\d+))?(?:[^\p{L}\p{N}.]|$)/u.exec(attributes);
  if (comm) emit(commute(module, comm[1]));
  for (const [attr, from, to, replacement] of [
    ['mp', lhs, rhs, 'Imp_'], ['mpr', rhs, lhs, 'Imp'],
  ]) {
    if (!new RegExp('(?:^|[^\\p{L}\\p{N}.])' + attr + '(?:\\s|,|$)', 'u').test(attributes)) continue;
    if (is) emit(section + '.' + to + '.of.' + from + suffix);
    else if (module.includes('Iff')) emit(module.replace('Iff', replacement));
  }
  for (const side of ['left', 'right']) {
    const attr = 'mp.' + side;
    if (!attributes.includes(attr)) continue;
    const at = tokens.indexOf('is', 1);
    const target = at < 0 ? undefined : project(
      [tokens[0], ...tokens.slice(at + 1), 'of', ...tokens.slice(1, at)].join('.'), side);
    if (target) emit(target);
    else log('Ignoring @[path, ' + attr + '] at ' + file + (at < 0 ? ' (no ' + String.fromCharCode(96) + 'is' + String.fromCharCode(96) + ' segment)' : ''));
  }
  for (const attr of ['mp.comm', 'mpr.comm']) {
    if (!attributes.includes(attr)) continue;
    if (tokens[2] !== 'is') {
      log('Ignoring @\\[path, ' + attr + '] at ' + file);
      continue;
    }
    const next = tokens.filter(token => token !== 'of');
    if (attr === 'mp.comm') [next[1], next[3]] = [next[3], next[1]];
    next[1] = transformPrefix(next[1]);
    next[2] = 'of';
    next[3] = transformPrefix(next[3]);
    emit(next.join('.'));
  }
  if (is) {
    if (attributes.includes('mp.mt')) emit([section, negate(lhs), 'of', negate(rhs)].join('.') + suffix);
    if (attributes.includes('mpr.mt')) emit([section, negate(rhs), 'of', negate(lhs)].join('.') + suffix);
    const tail = args ? '.of.' + args : '';
    if (attributes.includes('is.mt')) emit([section, negate(lhs), 'is', negate(rhs)].join('.') + tail);
    if (attributes.includes('comm.is')) emit([section, transformPrefix(lhs), 'is', transformPrefix(rhs)].join('.') + tail);
    if (attributes.includes('is.comm')) emit([section, transformPrefix(rhs), 'is', transformPrefix(lhs)].join('.') + tail);
  }
  const of = /^([a-zA-Z0-9_]+)\.(.+)\.of\.(.+)$/.exec(module);
  if (of) {
    const [, root, implies, given] = of;
    const standalone = attributes.replaceAll('mp.mt', '').replaceAll('mpr.mt', '');
    for (const [, mask] of standalone.matchAll(/(?:^|[^\p{L}\p{N}.])mt(?:\s+(\d+))?(?=[^\p{L}\p{N}]|$)/gu)) {
      const premises = given.split('.');
      const log2 = BigInt(mask || 0).toString(2).length - 1;
      let index = mask ? premises.length - 1 - log2 : 0;
      if (constructorOrder) index = premises.length - 1 - index;
      if (index < 0) index += premises.length;
      const conclusion = negate(premises[index] ?? '');
      if (index >= 0) premises[index] = negate(implies);
      emit([root, conclusion, 'of', ...premises].join('.'));
    }
  }
  for (const [, index] of attributes.matchAll(/subst\s+(\d+)/g)) {
    emit(module + (module.includes('.of.') ? '' : '.of') + '.Eq_' + index);
  }
  for (const side of ['left', 'right']) {
    const attr = 'And.' + side;
    if (!attributes.includes(attr)) continue;
    const target = project(module, side);
    if (target) emit(target);
    else log('Ignoring @[path, ' + attr + '] at ' + file);
  }
  return result;
}
