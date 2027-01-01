// A list of things to do as a state that is never changed, and a function that makes the next one.
const initialState = { items: [], filter: "all", nextId: 1 };

function reducer(state, action) {
  switch (action.type) {
    case "add":
      return { ...state, items: [...state.items, { id: state.nextId, title: action.title, isDone: false }], nextId: state.nextId + 1 };
    case "toggle":
      return { ...state, items: state.items.map(item => (item.id === action.id ? { ...item, isDone: !item.isDone } : item)) };
    case "remove":
      return { ...state, items: state.items.filter(item => item.id !== action.id) };
    case "show":
      return { ...state, filter: action.filter };
    default:
      return state;
  }
}

function render(state) {
  const visibleItems = state.items.filter(item => state.filter === "all" || (state.filter === "done" ? item.isDone : !item.isDone));
  const lines = visibleItems.map(item => `  <li class="${item.isDone ? "done" : "open"}">${item.title}</li>`);
  return `<ul data-filter="${state.filter}">\n${lines.join("\n")}\n</ul>`;
}

const actions = [
  { type: "add", title: "Buy milk" }, { type: "add", title: "Write a letter" }, { type: "add", title: "Water the plants" },
  { type: "toggle", id: 2 }, { type: "show", filter: "open" }, { type: "remove", id: 1 }, { type: "unknown" }, { type: "show", filter: "all" },
];
let currentState = initialState;
for (const action of actions) {
  currentState = reducer(currentState, action);
  print(action.type);
  print(render(currentState));
}
print(JSON.stringify(currentState));
