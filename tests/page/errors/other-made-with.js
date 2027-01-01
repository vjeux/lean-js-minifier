// The message is another one when the error is made, and a console can show that one.
class ParseError extends Error{name="No parse";at=3}print("begins");let e=new ParseError("a comma");e.message="a comma is missing";throw e
