// A library as they were before modules, on a page: a function gets the global object, and puts its one name there.
(function (root) {
  function Counter(labelText) {
    this.labelText = labelText;
    this.isOn = false;
  }
  Counter.prototype.toggle = function () {
    this.isOn = !this.isOn;
    return this.labelText + (this.isOn ? " on" : " off");
  };
  root.toggles = { create: function (labelText) { return new Counter(labelText); } };
})(globalThis);
this.switchLabel = "light";
var lightSwitch = toggles.create(switchLabel);
var switchButton = document.getElementById("button");
switchButton.addEventListener("click", function () {
  switchButton.textContent = lightSwitch.toggle();
});
