/**
 * Minimal VSCode-style extension host.
 *
 * Language extensions (see lean4.js) contribute `commands` and `keybindings`;
 * the host activates only the extensions whose `when(context)` predicate
 * matches the current editor, then dispatches keybindings to their commands.
 * This mirrors VSCode's split between the workbench (keybinding/command
 * services) and language extensions (e.g. the Lean 4 extension).
 */

function matchesBinding(binding, event) {
	if (String(event.key).toLowerCase() !== String(binding.key).toLowerCase()) return false;
	return !!binding.ctrl === event.ctrlKey
		&& !!binding.shift === event.shiftKey
		&& !!binding.alt === event.altKey
		&& !!binding.meta === event.metaKey;
}

export default class ExtensionHost {
	constructor() {
		this.extensions = [];
	}

	register(extension) {
		this.extensions.push(extension);
		return this;
	}

	/** Extensions active for this editor context (VSCode `activationEvents`). */
	active(context) {
		return this.extensions.filter((ext) => !ext.when || ext.when(context));
	}

	/**
	 * Dispatch a keydown to the first active extension binding that matches.
	 * Returns true when a command handled the event so the caller can
	 * preventDefault the browser's default action.
	 */
	handleKeydown(event, context) {
		for (const ext of this.active(context)) {
			const binding = (ext.keybindings || []).find((b) => matchesBinding(b, event));
			const command = binding && ext.commands && ext.commands[binding.command];
			if (command) {
				command(context);
				return true;
			}
		}
		return false;
	}
}
