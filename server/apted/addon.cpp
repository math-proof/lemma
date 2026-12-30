#include <napi.h>
#include <algorithm>
#include <cmath>
#include <stdexcept>
#include <label/string_label.h>
#include <ted/apted_tree_index.h>

namespace {
using Tree = node::Node<label::StringLabel>;
struct Costs {
  double insertion, deletion, rename;
  double ins(int) const { return insertion; }
  double del(int) const { return deletion; }
  double ren(int a, int b) const { return a == b ? 0 : std::min(rename, insertion + deletion); }
};

Tree readTree(Napi::Value value, unsigned depth = 0) {
  if (!value.IsArray() || depth > 128) throw std::invalid_argument("Invalid APTED tree");
  auto array = value.As<Napi::Array>();
  auto name = array.Get(uint32_t(0));
  if (!name.IsString()) throw std::invalid_argument("Invalid label");
  Tree tree{label::StringLabel(name.As<Napi::String>().Utf8Value())};
  for (uint32_t i = 1; i < array.Length(); ++i)
    tree.add_child(readTree(array.Get(i), depth + 1));
  return tree;
}

class Batch final : public Napi::AsyncWorker {
  Napi::Promise::Deferred deferred;
  Costs costs;
  std::vector<Tree> trees;
  std::vector<double> scores;
 public:
  Batch(Napi::Env env, Costs c, std::vector<Tree> input)
      : AsyncWorker(env), deferred(Napi::Promise::Deferred::New(env)), costs(c), trees(std::move(input)) {}
  Napi::Promise promise() { return deferred.Promise(); }
  void Execute() override {
    label::LabelDictionary<label::StringLabel> labels;
    node::TreeIndexAPTED query;
    node::index_tree(query, trees.front(), labels, costs);
    const int size = trees.front().get_tree_size();
    for (size_t i = 1; i < trees.size(); ++i) {
      node::TreeIndexAPTED candidate;
      node::index_tree(candidate, trees[i], labels, costs);
      ted::APTEDTreeIndex<Costs> algorithm(costs);
      double distance = algorithm.ted(query, candidate);
      int n = trees[i].get_tree_size();
      // Delete everything and insert everything is always a valid edit script.
      double bound = size * costs.deletion + n * costs.insertion;
      if (!std::isfinite(distance)) throw std::runtime_error("Invalid APTED distance");
      scores.push_back(std::clamp(1.0 - distance / bound, 0.0, 1.0));
    }
  }
  void OnOK() override {
    auto result = Napi::Array::New(Env(), scores.size());
    for (uint32_t i = 0; i < scores.size(); ++i) result.Set(i, scores[i]);
    deferred.Resolve(result);
  }
  void OnError(const Napi::Error& error) override { deferred.Reject(error.Value()); }
};

Napi::Value start(const Napi::CallbackInfo& info) {
  try {
    auto input = info[0].As<Napi::Array>();
    if (!info[0].IsArray() || !input.Length()) throw std::invalid_argument("Missing query");
    std::vector<Tree> trees;
    for (uint32_t i = 0; i < input.Length(); ++i) trees.push_back(readTree(input.Get(i)));
    Costs costs{info[1].ToNumber(), info[2].ToNumber(), info[3].ToNumber()};
    auto job = new Batch(info.Env(), costs, std::move(trees));
    auto promise = job->promise();
    job->Queue();
    return promise;
  } catch (const std::exception& e) {
    throw Napi::TypeError::New(info.Env(), e.what());
  }
}
Napi::Object init(Napi::Env env, Napi::Object exports) {
  exports.Set("batch", Napi::Function::New(env, start));
  return exports;
}
}
NODE_API_MODULE(apted, init)
