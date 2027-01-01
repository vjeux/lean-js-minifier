// Classes that inherit from each other, with getters, static methods and super.
class Figure {
  constructor(figureName) {
    this.figureName = figureName;
    Figure.createdCount++;
  }
  get area() { return 0; }
  describe() {
    return this.figureName + " with an area of " + this.area.toFixed(1);
  }
  static compare(firstFigure, secondFigure) {
    return firstFigure.area - secondFigure.area;
  }
}
Figure.createdCount = 0;

class Rectangle extends Figure {
  constructor(width, height) {
    super("rectangle");
    this.width = width;
    this.height = height;
  }
  get area() { return this.width * this.height; }
}

class Square extends Rectangle {
  constructor(side) {
    super(side, side);
    this.figureName = "square";
  }
  describe() {
    return super.describe() + " and a side of " + this.width;
  }
}

class Circle extends Figure {
  constructor(radius) {
    super("circle");
    this.radius = radius;
  }
  get area() { return Math.PI * this.radius ** 2; }
}

const figures = [new Rectangle(3, 4), new Circle(1.5), new Square(2), new Circle(2.5), new Rectangle(1, 1.5), new Square(5)];
figures.sort(Figure.compare);
figures.forEach(figure => print(figure.describe()));
print(Figure.createdCount + " figures, " + figures.filter(figure => figure instanceof Square).length + " of them squares");
