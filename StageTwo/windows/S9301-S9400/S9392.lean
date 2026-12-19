import Direct300.Schedule

namespace Direct300.S9392

def slice : Slice := ⟨32170548248, 32173820724, 109347147154, 109358791101, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204530 := by decide +kernel

def plan : Schedule 32170548248 32173820724 109347147154 109358791101 :=
  .leaf slice bounds.1

end Direct300.S9392
