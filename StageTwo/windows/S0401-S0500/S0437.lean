import Direct300.Schedule

namespace Direct300.S0437

def slice : Slice := ⟨1731886326, 1735646719, 5081281232, 5092913201, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 235025 := by decide +kernel

def plan : Schedule 1731886326 1735646719 5081281232 5092913201 :=
  .leaf slice bounds.1

end Direct300.S0437
