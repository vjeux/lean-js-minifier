// An elevator that goes up and down between the floors.
const LOWEST_FLOOR = 0;
const HIGHEST_FLOOR = 5;

const elevator = {
  currentFloor: LOWEST_FLOOR,
  direction: 1,
  move() {
    if (this.currentFloor === HIGHEST_FLOOR) {
      this.direction = -1;
    } else if (this.currentFloor === LOWEST_FLOOR) {
      this.direction = 1;
    }
    this.currentFloor += this.direction;
  },
  describe() {
    const arrow = this.direction > 0 ? "up" : "down";
    return "Floor " + this.currentFloor + ", going " + arrow;
  }
};

const elevatorButton = document.getElementById("button");
elevatorButton.textContent = elevator.describe();
elevatorButton.addEventListener("click", function () {
  elevator.move();
  elevatorButton.textContent = elevator.describe();
});
