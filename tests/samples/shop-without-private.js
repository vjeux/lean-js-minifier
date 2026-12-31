/**
 * The shop of shop.js without its private field, which Closure Compiler doesn't read.
 */
var TAX_RATE = 0.2;

class Item {
  constructor(identifier, title, unitPrice) {
    this.identifier = identifier;
    this.title = title;
    this.unitPrice = unitPrice;
  }
}

class Basket {
  constructor() {
    this.entries = [];
    this.discountRate = 0;
  }
  add(item, quantity) {
    // the same item twice is one entry
    const existing = this.entries.find(entry => entry.item.identifier === item.identifier);
    if (existing) {
      existing.quantity += quantity;
    } else {
      this.entries.push({ item, quantity });
    }
    return this;
  }
  applyDiscount(discountRate) {
    this.discountRate = discountRate;
    return this;
  }
  get totalPrice() {
    const net = this.entries.reduce((sum, { item, quantity }) => sum + item.unitPrice * quantity, 0);
    return net * (1 - this.discountRate) * (1 + TAX_RATE);
  }
  unusedHelper() { return "never called"; }
}

const basket = new Basket();
basket.add(new Item("a1", "Tea", 4.5), 2).add(new Item("b2", "Cup", 12), 1).add(new Item("a1", "Tea", 4.5), 1);
basket.applyDiscount(0.1);
for (const { item, quantity } of basket.entries) print(item.title + " x" + quantity);
print("Total: " + basket.totalPrice.toFixed(2));
