import Direct300.Schedule

namespace Direct300.S0757

def slice : Slice := ⟨2917982364, 2921644545, 8803511509, 8815143477, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228887 := by decide +kernel

def plan : Schedule 2917982364 2921644545 8803511509 8815143477 :=
  .leaf slice bounds.1

end Direct300.S0757
