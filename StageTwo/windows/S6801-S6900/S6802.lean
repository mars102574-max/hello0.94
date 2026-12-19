import Direct300.Schedule

namespace Direct300.S6802

def slice : Slice := ⟨23639032300, 23642350511, 79189318191, 79200962142, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207389 := by decide +kernel

def plan : Schedule 23639032300 23642350511 79189318191 79200962142 :=
  .leaf slice bounds.1

end Direct300.S6802
