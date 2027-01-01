// A lamp as a class, which tells its listeners when it changes.
class Lamp {
  constructor(levels) {
    this.levels = levels;
    this.level = 0;
    this.listeners = [];
  }
  onChange(listener) {
    this.listeners.push(listener);
  }
  get brightness() {
    return Math.round(this.level / (this.levels - 1) * 100);
  }
  press() {
    this.level = (this.level + 1) % this.levels;
    for (const listener of this.listeners) listener(this);
  }
}

const button = document.getElementById("button");
const lamp = new Lamp(4);
lamp.onChange(({ brightness }) => {
  button.textContent = brightness === 0 ? "off" : `${brightness}%`;
});
button.addEventListener("click", () => lamp.press());
