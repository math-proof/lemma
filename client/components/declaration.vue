<template>
    <div class=declaration>
        <renderLean :text=lean :index="[index]"></renderLean>
    </div>
</template>

<script setup>
import Vue from "../js/vue.js";
import renderLean from "./renderLean.vue";

console.log('import declaration.vue');

const props = defineProps(['lean', 'index']);

const self = new Vue({
    props,

    data() {
        return {
            postname: 'declaration',
        };
    },

    computed: {
        renderLean() {
            return this.$parent.renderLean;
        },
    },

    methods: {
        click_left() {
        },
    },
});
</script>

<style>
div.declaration .cm-s-indent {
	margin-left: -0.2em;
}

div.declaration {
    margin-bottom: 1em;
}
</style>
