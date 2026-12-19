import Direct300.Schedule

namespace Direct300.S8969

def slice : Slice := ⟨30784933214, 30788212147, 104421756555, 104433400503, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204934 := by decide +kernel

def plan : Schedule 30784933214 30788212147 104421756555 104433400503 :=
  .leaf slice bounds.1

end Direct300.S8969
