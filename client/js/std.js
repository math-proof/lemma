/**
 * Shared non-Python utilities: DOM helpers, HTTP, Vue SFC `createApp`,
 * cookies, clipboard, URL/query helpers, SSE, etc.
 *
 * Depends on `py.js` globals (prototype patches, range, getitem, Rational, …).
 * Classic-script load order: py.js then std.js.
 */
if (typeof window !== 'undefined' && typeof document !== 'undefined') {
NodeList.prototype.indexOf = function(e) {
	for (var i = 0; i < this.length; ++i) {
		if (this[i] == e)
			return i;
	}
	return -1;
};

NodeList.prototype.pop = function() {
	var lastChild = this[this.length - 1];
	lastChild.remove();
	return lastChild;
};

NodeList.prototype.shift = function() {
	var firstChild = this[0];
	firstChild.remove();
	return firstChild;
};

NodeList.prototype.reverse = function() {
	return [...this].reverse();
};

NodeList.prototype.splice = function() {
	var [index, howmany, ...items] = arguments;
	var deletes = [];
	if (index < 0)
		index = this.length + index;

	var parent = this[0].parentElement;

	for (var i = index; i < index + howmany; ++i) {
		deletes.push(this[i]);
	}

	for (let node of deletes) {
		node.remove();
	}

	if (items) {
		if (index == this.length) {
			for (let item of items)
				parent.appendChild(item);
		}
		else {
			var pivot = this[index];
			for (let item of items)
				parent.insertBefore(item, pivot);
		}
	}

	return this;
};

NodeList.prototype.slice = function(start, end) {
	return [...this].slice(start, end);
};

NodeList.prototype.back = function() {
	return this[this.length - 1];
};

NodeList.prototype.map = function(fn) {
	return [...this].map(fn);
};

NodeList.prototype.filter = function(fn) {
	return [...this].filter(fn);
};

HTMLCollection.prototype.slice = function(start, end) {
	var list = [...this];
	if (end < 0)
		end += list.length;

	if (start < 0)
		start += list.length;

	return list.slice(start, end);
};

HTMLCollection.prototype.indexOf = function(e) {
	for (var i = 0; i < this.length; ++i) {
		if (this[i] == e)
			return i;
	}
	return -1;
};

// https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Operators/Spread_syntax
HTMLCollection.prototype.splice = function() {
	var [index, howmany, ...items] = arguments;
	var deletes = [];
	if (index < 0)
		index = this.length + index;

	var parent = this[0].parentElement;

	for (var i = index; i < index + howmany; ++i) {
		deletes.push(this[i]);
	}

	for (let node of deletes) {
		node.remove();
	}

	if (items) {
		if (index == this.length) {
			for (let item of items)
				parent.appendChild(item);
		}
		else {
			var pivot = this[index];
			for (let item of items)
				parent.insertBefore(item, pivot);
		}
	}

	return this;
};

HTMLCollection.prototype.map = function(f) {
	return [...this].map(f);
};

HTMLCollection.prototype.filter = function(f) {
	return [...this].filter(f);
};

HTMLCollection.prototype.back = function() {
	return this[this.length - 1];
};

HTMLElement.prototype.getScrollTop = function() {
	var scrollTop = 0;

	var current = this;
	while (current !== null) {
		scrollTop += current.scrollTop;
		current = current.parentElement;
	}

	return scrollTop;
};

HTMLElement.prototype.getOffsetTop = function() {
	var offsetTop = 0;

	var current = this;
	while (current !== null) {
		offsetTop += current.offsetTop;
		current = current.offsetParent;
	}

	return offsetTop;
};

HTMLElement.prototype.getScrollLeft = function() {
	var scrollLeft = 0;

	var current = this;
	while (current !== null) {
		scrollLeft += current.scrollLeft;
		current = current.parentElement;
	}

	return scrollLeft;
};

HTMLElement.prototype.getOffsetLeft = function() {
	var offsetLeft = 0;

	var current = this;
	while (current !== null) {
		offsetLeft += current.offsetLeft;
		current = current.offsetParent;
	}

	return offsetLeft;
};

HTMLElement.prototype.coordinate = function(rate_x, rate_y) {
	var rect = this.getBoundingClientRect();
	return [rect.x + rect.width * rate_x, rect.y + rect.height * rate_y];
};

HTMLElement.prototype.contain = function(x0, y0) {
	var rect = this.getBoundingClientRect();
	return x0 >= rect.x && x0 < rect.x + rect.width && y0 >= rect.y && y0 < rect.y + rect.height;
};

HTMLElement.prototype.center = function() {
	return this.coordinate(0.5, 0.5);
};

HTMLElement.prototype.distance = function(rhs) {
	var [x0, y0] = this.center();
	if (!Array.isArray(rhs))
		rhs = rhs.center();

	var [x1, y1] = rhs;
	return distance(x0, y0, x1, y1);
};

HTMLElement.prototype.hiddenStatus = function() {
	const {scrollLeft, scrollTop, clientWidth, clientHeight} = document.documentElement;
	var offsetLeft = this.getOffsetLeft() - scrollLeft;
	var offsetTop = this.getOffsetTop() - scrollTop;
	var {offsetWidth, offsetHeight} = this;

	var hidden = {};
	if (offsetTop < 0)
		hidden.y = offsetTop;
	else if (offsetTop + offsetHeight > clientHeight)
		hidden.y = offsetTop + offsetHeight - clientHeight;

	if (offsetLeft < 0)
		hidden.x = offsetLeft;
	else if (offsetLeft + offsetWidth > clientWidth)
		hidden.x = offsetLeft + offsetWidth - clientWidth;
	return hidden;
};
}



function octet_stream_post(url, data, successCallback, errorCallback) {
	var {filename, binary} = data;
	var xhr = new XMLHttpRequest();
	xhr.open("POST", url);
	xhr.setRequestHeader('filename', filename);
	xhr.overrideMimeType("application/octet-stream");
	if(xhr.sendAsBinary)
		xhr.sendAsBinary(binary);
	else
		xhr.send(binary);

	xhr.onreadystatechange = function(event){
		if(xhr.readyState===4){
			if(xhr.status===200){
				var jqXHR = event.target;
				if (successCallback) {
					successCallback(JSON.parse(jqXHR.responseText));
				}
			}else{
				if (errorCallback) {
					errorCallback(jqXHR.responseText);
				}
			}
		}
	}
}

function getParameterByName(name, defaultValue) {
	return new URLSearchParams(window.location.search).get(name) || defaultValue;
}

function getParameter(name, evaluate) {
	var attrs = [];
	for (var m of name.matchAll(/\[([^\[\]]+)\]/g)) {
		attrs.push(m[1]);
	}
	name = name.replace(/(\[[^\[\]]+\])/g, "");
	var reg = new RegExp("(?<=^|&)" + name + "((?:\\[[^\\[\\]]+\\])*)=([^&]*)(?=&|$)", 'g');
	var {search} = window.location;
	if (search.startsWith("?")) {
		search = search.substr(1);
		var result = {};
		var hit = false;
		for (var m of search.matchAll(reg)) {
			var attr = m[1];
			var expr = unescape(m[2]);
			if (evaluate) {
				if (expr && expr.isString)
					expr = eval(expr);
			}
			if (attr) {
				var arglist = [];
				for (var m of attr.matchAll(/\[([^\[\]]+)\]/g)) {
					arglist.push(m[1]);
				}

				if (attrs.length) {
					if (attrs.equals(arglist))
						return expr;

					if (attrs.length >= arglist.length || arglist.slice(0, attrs.length).equals(attrs))
						continue;

					arglist = arglist.slice(attrs.length);
				}
				setitem(result, ...arglist, expr);
				hit = true;
			}
			else {
				if (!attrs.length) {
					return expr;
				}
			}
		}
		if (hit) {
			if (!attrs.length) {
				return list(result);
			}
		}
	}
}

function getParameters() {
	var kwargs = {};
	var search = window.location.search;
	if (search.startsWith("?")) {
		for (var tuple of search.slice(1).split('&')) {
			input_kwargs(kwargs, ...tuple.split('='));
		}
	}

	return kwargs;
}

function params(href) {
	var search;
	if (href != null) {
		search = href.slice(href.indexOf('?'));
	}
	else {
		search = location.search;
	}

	var kwargs = {};
	var query = search.substring(1);
	var vars = query.split("&");
	for (var i = 0; i < vars.length; ++i) {
		var pair = vars[i].split("=");
		kwargs[pair[0]] = pair[1];
	}

	return kwargs;
}

function quote_html(param) {
	return param.replace(/&/g, "&amp;").replace(/'/g, "&apos;").replace(/\\/, "\\\\");
}

function str_html(param) {
	return param.replace(/&/g, "&amp;").replace(/<(?=[a-zA-Z!/])/g, "&lt;");
}

function quote(param) {
	return param.replace(/\\/, "\\\\").replace(/'/g, "\\'");
}

function isEnglish(ch) {
	return ch >= 'a' && ch <= 'z' || ch >= 'A' && ch <= 'Z' || ch >= 'ａ' && ch <= 'ｚ' || ch >= 'Ａ' && ch <= 'Ｚ'
		|| ch >= '0' && ch <= '9' || ch >= '０' && ch <= '９';
}

function deepCopy(obj, excludes) {
	var result, oClass = getClass(obj);

	if (oClass == "Object")
		result = {};
	else if (oClass == "Array") {
		result = [];

		for (var copy of obj) {
			if (getClass(copy) == "Object")
				result.push(deepCopy(copy, excludes));
			else if (getClass(copy) == "Array")
				result.push(deepCopy(copy, excludes));
			else
				result.push(copy);
		}

		return result;
	}
	else
		return obj;

	for (var i in obj) {
		var copy = obj[i];
		if (excludes && excludes.contains(i))
			result[i] = copy;
		else if (getClass(copy) == "Object")
			result[i] = deepCopy(copy, excludes);
		else if (getClass(copy) == "Array")
			result[i] = deepCopy(copy, excludes);
		else
			result[i] = copy;
	}

	if (obj.__proto__)
		result.__proto__ = obj.__proto__;
	return result;
}


function distance() {
	if (arguments.length == 4)
		var [x0, y0, x1, y1] = arguments;
	else if (arguments.length == 2)
		var [[x0, y0], [x1, y1]] = arguments;
	else
		throw new Error("arguments.length == 2 || arguments.length == 4");

	var dx = x1.sub(x0);
	var dy = y1.sub(y0);
	return dx.mul(dx).add(dy.mul(dy)).sqrt();
}


function partitionText(text, d){
	var n = text.length;
	var lengths = [n / d].repeat(d);
	if (n % d){
		for (var i of range(n % d)){
			lengths[i] += 1;
		}
	}

	var start = 0;
	var arr = [];
	for (var length of lengths){
		stop = start + length;
		arr.push(text.slice(start, stop));
		start = stop;
	}

	for (var i of range(1, arr.length)){
		var m0 = arr[i - 1].match(/[a-z]+$/);
		var m1 = arr[i].match(/^[a-z]+/);
		if (m0 && m1){
			m0 = m0[0];
			m1 = m1[0];

			if (m0.length < m1.length) {
				arr[i - 1] = arr[i - 1].slice(0, arr[i - 1].length - m0.length);
				arr[i] = m0 + arr[i];
			}
			else {
				arr[i - 1] = arr[i - 1] + m1;
				arr[i] = arr[i].slice(m1.length);
			}
		}
	}
	return arr;
}


function split_filename(filename){
	var index = filename.lastIndexOf('.');
	if (index >= 0) {
		var basename = filename.slice(0, index);
		var extension = filename.slice(index + 1);
		return [basename, extension];
	}
	else {
		return [filename, ''];
	}
}

function convertWithAlignment() {
	var arr = [...arguments];
    var res = [''].repeat(arr.length);

    var size = len(arr[0]);
    for (var j of range(size)) {
        var l = [0].repeat(len(arr))

        for (var i of range(len(arr))) {
            res[i] += arr[i][j] + ' ';
            l[i] = strlen(arr[i][j]);
		}

        var maxLength = max(l);
        for (var i of range(len(arr))) {
            res[i] += ' '.repeat(maxLength - l[i]);
        }
	}

    return res;
}

function addCSS(cssText){
	var head = document.head || document.getElementsByTagName('head')[0];
	var style = document.createElement('style');
	style.appendChild(document.createTextNode(cssText));
	head.appendChild(style);
}

function computed(cls, attr) {
	if (arguments.length > 2) {
		var [cls, ...attr] = arguments;
		for (var attr of attr) {
			computed(cls, attr);
		}
	}
	else {
		cls.prototype.__defineGetter__(attr, function() {
			var _attr = '_' + attr;
			if (!this[_attr]) {
				this[_attr] = cls[attr](this);
			}
			return this[_attr];
		});
	}
}

function parseTSV(data) {
    var {data, meta, errors} = Papa.parse(data, { skipEmptyLines: true });

    var [fields, ...data] = data;
    //console.log(fields);
    //console.log(data);

    data = data.map(args => {
    	var obj = {};
    	for (var [key, value] of zip(fields, args)) {
    		obj[key] = value;
    	}
    	return obj;
    });

    return data;
}

function get_url(kwargs) {
	return get_url_array(kwargs).map(args => {
		var [key, value] = args;
		for (var i of range(1, key.length)) {
			key[i] = `[${key[i]}]`;
		}
		key = key.join('');
		return `${key}=${value}`;
	}).join('&');
}

function get_url_array(kwargs) {
	var url = [];
	for (var key in kwargs) {
		var value = kwargs[key];
		if (value == null) {
			url.push([[key], value]);
		}
		else if (value.isArray) {
			var obj = {};
			for (var [i, value] of enumerate(value)) {
				if (value != null)
					obj[i] = value;
			}

			for (var args of get_url_array(obj)) {
				url.push([[key, ...args[0]], args[1]]);
			}
		}
		else if (value.constructor == Object) {
			for (var args of get_url_array(value)) {
				url.push([[key, ...args[0]], args[1]]);
			}
		}
		else {
			url.push([[key], value]);
		}
	}

	return url;
}

class Cookie {
	constructor() {
		this.dict = {};
		//console.log("document.cookie : " + document.cookie);
		var cookie = document.cookie.split(";");
		// console.log(cookie);
		for (var i = 0; i < cookie.length; ++i) {
			var pair = cookie[i].trim().split("=");
			if (pair.length != 2)
				continue;
			// console.log(pair);
			this.dict[pair[0]] = unescape(pair[1]);
		}
	}

	set(key, value) {
		if (!key || !value) {
			this.del(key);
			return;
		}

		document.cookie = key + "=" + escape(value);
		this.dict[key] = value;
		console.log("cookie : " + document.cookie);
		console.log("this.dict = ");
		console.log(this.dict);
	}

	get(key) {
		return this.dict[key];
	}

	del(key) {
		var expires = new Date();
		expires.setTime(expires.getTime() - 10);
		document.cookie = key + '=' + escape('null') + ';expires=' + expires.toGMTString();
		delete this.dict[key];
	}
}

if (typeof document !== 'undefined') {
	Cookie.instance = new Cookie();
}

if (typeof window !== 'undefined') {
	// TEMP DEBUG: collect uncaught errors with stacks (remove after CM6 migration debugging)
	window.__errLog = [];
	window.addEventListener('unhandledrejection', e => window.__errLog.push('REJECTION: ' + (e.reason && e.reason.stack || e.reason)));
	window.addEventListener('error', e => window.__errLog.push('ERROR: ' + e.message + ' @ ' + e.filename + ':' + e.lineno + ':' + e.colno));
}

/**
 * @param {string} component  SFC base name under client/components/
 * @param {Record<string, unknown>} data  Root $data passed as props to the child; each own key is bound with onUpdate:key
 * @param {string} [id='root']  Mount target element id
 */
async function createApp(component, data, id) {
	const Vue = window.Vue;
	const pages = window.__vuePages;
	const load = window.__loadVueComponent;
	if (!Vue || typeof load !== 'function' || !pages || !pages[component])
		throw new Error("Vue bundle is not loaded (dist/vue/pages.js): " + component);
	const loaded = await load(component);
	const Comp = loaded.default;

	id ||= 'root';
	var div = document.createElement('div');
	div.setAttribute('id', id);

	if (document.body == null){
		document.body = document.createElement('body');
	}
	document.body.appendChild(div);

	data ||= {};
	const $data = Vue.reactive(data);
	const Root = {
		setup(_, { expose }) {
			expose({ $data, ...Vue.toRefs($data) });
			return () => {
				const props = {};
				for (const key in data) {
					props[key] = $data[key];
					props[`onUpdate:${key}`] = (value) => { $data[key] = value; };
				}
				return Vue.h(Comp, props);
			};
		},
	};

	var app = Vue.createApp(Root);
	app.mount('#' + id);
	return app;
}

function track_mounted(tag){
	return {
		mounted(el, binding){
			++binding.instance.mounted[tag];
		},

		unmounted(el, binding){
			--binding.instance.mounted[tag];
			console.assert(binding.instance.mounted[tag] >= 0, "binding.instance.mounted[tag] >= 0");
		},
	};
}

function topologicalSortDepthFirst(graph) {
    const L = [];
    const permanentMark = new Set();
    const temporaryMark = new Set();

    function visit(n) {
        if (permanentMark.has(n))
            return;
        if (temporaryMark.has(n))
            throw new Error('Cycle detected');
        temporaryMark.add(n);
        for (let m of graph[n])
            visit(m);
        temporaryMark.delete(n);
        permanentMark.add(n);
        L.push(n);
    }

    try {
        for (let n in graph)
            visit(n);
    } catch (e) {
        return;
    }

    return L;
}

console.log("import std.js");
Object.assign(globalThis, {
	Cookie,
	addCSS,
	computed,
	convertWithAlignment,
	createApp,
	deepCopy,
	distance,
	getParameter,
	getParameterByName,
	getParameters,
	get_url,
	get_url_array,
	isEnglish,
	octet_stream_post,
	params,
	parseTSV,
	partitionText,
	quote,
	quote_html,
	split_filename,
	str_html,
	topologicalSortDepthFirst,
	track_mounted,
});
