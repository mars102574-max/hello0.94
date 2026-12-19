import Direct300.Schedule

namespace Direct300.S7439

def slice : Slice := ⟨25748591455, 25751896851, 86606513965, 86618157912, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206588 := by decide +kernel

def plan : Schedule 25748591455 25751896851 86606513965 86618157912 :=
  .leaf slice bounds.1

end Direct300.S7439
