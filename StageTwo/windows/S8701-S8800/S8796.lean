import Direct300.Schedule

namespace Direct300.S8796

def slice : Slice := ⟨30217440524, 30220722193, 102407353308, 102418997255, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205105 := by decide +kernel

def plan : Schedule 30217440524 30220722193 102407353308 102418997255 :=
  .leaf slice bounds.1

end Direct300.S8796
