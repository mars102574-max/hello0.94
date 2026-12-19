import Direct300.Schedule

namespace Direct300.S0740

def slice : Slice := ⟨2855689764, 2859355907, 8605768025, 8617399995, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229134 := by decide +kernel

def plan : Schedule 2855689764 2859355907 8605768025 8617399995 :=
  .leaf slice bounds.1

end Direct300.S0740
