import Direct300.Schedule

namespace Direct300.S0639

def slice : Slice := ⟨2484128522, 2487820461, 7430939093, 7442571063, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230747 := by decide +kernel

def plan : Schedule 2484128522 2487820461 7430939093 7442571063 :=
  .leaf slice bounds.1

end Direct300.S0639
