// Shared clipboard directive/helper, conventionally imported (no global ClipboardJS needed).
// ES module so vite bundles clipboard into the client build.
import ClipboardJS from "clipboard";

const clipboard = {
	instance: null,

	contextmenu(event) {
		event.stopPropagation();
		event.preventDefault();
		clipboard.instance.onClick(event);
	},

	mounted(el) {
		var {tagName, id} = el;
		if (id) {
			id = id.replace(/([.:])/g, '\\$1');
			tagName += `#${id}`;
		}

		if (!el.getAttribute('data-clipboard-action'))
			el.setAttribute('data-clipboard-action', 'copy');
		el.setAttribute('data-clipboard-target', '[data-clipboard-action="copy"]');

		el.addEventListener('contextmenu', clipboard.contextmenu);

		if (!clipboard.instance) {
			var instance = clipboard.instance = new ClipboardJS(`${tagName}[data-clipboard-action="copy"]`);

			instance.on('success', function(event) {
				var {trigger} = event;
				if (trigger.getAttribute('data-clipboard-text')) {
					var range = document.createRange();
					range.selectNodeContents(trigger);
					var selection = window.getSelection();
					selection.removeAllRanges();
					selection.addRange(range);
				}
				else
					console.log(event);
			});

			instance.on('error', function(event) {
				console.log(event);
				event.clearSelection();
			});

			// Store the original onClick function
			const onClick = ClipboardJS.prototype.onClick;

			// Override the onClick function
			ClipboardJS.prototype.onClick = function(event) {
				// Check if the event is a left-click (event.button === 0)
				if (event.button === 0)
					// Do nothing for left-click
					return;
				// Call the original onClick function for other events (e.g., right-click)
				onClick.call(this, event);
			};
		}
	},
};

export { clipboard };
