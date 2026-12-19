import Direct300.Schedule

namespace Direct300.S6014

def slice : Slice := ⟨21017422669, 21020758664, 70013886060, 70025530011, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208500 := by decide +kernel

def plan : Schedule 21017422669 21020758664 70013886060 70025530011 :=
  .leaf slice bounds.1

end Direct300.S6014
