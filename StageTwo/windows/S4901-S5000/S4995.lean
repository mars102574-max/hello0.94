import Direct300.Schedule

namespace Direct300.S4995

def slice : Slice := ⟨17604652353, 17608015517, 58148701616, 58160345565, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210198 := by decide +kernel

def plan : Schedule 17604652353 17608015517 58148701616 58160345565 :=
  .leaf slice bounds.1

end Direct300.S4995
