<template>
	<span v-html="self.root.html"></span>
</template>

<script setup>
import Vue from "../js/vue.js"

const props = defineProps({
	root: Object,
});

const self = new Vue({
	props,
});
</script>
