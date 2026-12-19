import Direct300.Schedule

namespace Direct300.S4994

def slice : Slice := ⟨17601289159, 17604652353, 58137057667, 58148701616, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210200 := by decide +kernel

def plan : Schedule 17601289159 17604652353 58137057667 58148701616 :=
  .leaf slice bounds.1

end Direct300.S4994
