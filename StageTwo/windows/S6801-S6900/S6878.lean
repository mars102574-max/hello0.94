import Direct300.Schedule

namespace Direct300.S6878

def slice : Slice := ⟨23891156329, 23894472944, 80074258346, 80085902297, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207289 := by decide +kernel

def plan : Schedule 23891156329 23894472944 80074258346 80085902297 :=
  .leaf slice bounds.1

end Direct300.S6878
