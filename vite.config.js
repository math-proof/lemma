import { defineConfig } from "vite";
import vue from "@vitejs/plugin-vue";
import fs from "fs";
import path from "path";
import { fileURLToPath } from "url";

const root = path.dirname(fileURLToPath(import.meta.url));

export default defineConfig({
	// Relative asset URLs: bundled CSS font/chunk references must resolve under
	// the deployment prefix (/<userSegment>/dist/vue/…), not site root /assets/.
	base: "./",
	plugins: [
		vue(),
		{
			// KaTeX stylesheet for the server-rendered markdown pages (markdown.ejs),
			// which load no JS bundle. Fonts are emitted flat by the bundled CSS, so
			// rewrite `url(fonts/…)` to `url(./…)`.
			name: "emit-katex-css",
			generateBundle() {
				const src = fs.readFileSync(path.join(root, "node_modules/katex/dist/katex.min.css"), "utf8");
				this.emitFile({
					type: "asset",
					fileName: "assets/katex.css",
					source: src.replace(/url\(fonts\//g, "url(./"),
				});
			},
		},
	],
	build: {
		outDir: path.join(root, "dist/vue"),
		emptyOutDir: true,
		cssCodeSplit: false,
		rollupOptions: {
			preserveEntrySignatures: "strict",
			input: {
				vuePages: path.join(root, "client/js/vuePages.js"),
				codemirrorBoot: path.join(root, "client/js/codemirrorBoot.js"),
				katex: path.join(root, "client/js/katex.js"),
			},
			output: {
				format: "es",
				entryFileNames(chunk) {
					if (chunk.name === "vuePages") return "pages.js";
					if (chunk.name === "codemirrorBoot") return "codemirror.js";
					if (chunk.name === "katex") return "katex.js";
					return "chunks/[name]-[hash].js";
				},
				chunkFileNames: "chunks/[name]-[hash].js",
				assetFileNames: "assets/[name][extname]",
			},
		},
	},
});
