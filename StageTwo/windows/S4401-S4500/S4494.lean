import Direct300.Schedule

namespace Direct300.S4494

def slice : Slice := ⟨15915850825, 15919229651, 52315082964, 52326726911, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211177 := by decide +kernel

def plan : Schedule 15915850825 15919229651 52315082964 52326726911 :=
  .leaf slice bounds.1

end Direct300.S4494
