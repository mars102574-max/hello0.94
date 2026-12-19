import Direct300.Schedule

namespace Direct300.S5274

def slice : Slice := ⟨18541852381, 18545207546, 61397363501, 61409007448, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209698 := by decide +kernel

def plan : Schedule 18541852381 18545207546 61397363501 61409007448 :=
  .leaf slice bounds.1

end Direct300.S5274
