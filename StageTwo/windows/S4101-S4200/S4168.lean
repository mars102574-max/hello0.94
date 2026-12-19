import Direct300.Schedule

namespace Direct300.S4168

def slice : Slice := ⟨14812476881, 14815867264, 48518940271, 48530585282, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211899 := by decide +kernel

def plan : Schedule 14812476881 14815867264 48518940271 48530585282 :=
  .leaf slice bounds.1

end Direct300.S4168
