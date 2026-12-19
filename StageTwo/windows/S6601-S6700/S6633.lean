import Direct300.Schedule

namespace Direct300.S6633

def slice : Slice := ⟨23077948527, 23081270357, 77221490742, 77233134693, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207615 := by decide +kernel

def plan : Schedule 23077948527 23081270357 77221490742 77233134693 :=
  .leaf slice bounds.1

end Direct300.S6633
