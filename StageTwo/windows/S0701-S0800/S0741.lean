import Direct300.Schedule

namespace Direct300.S0741

def slice : Slice := ⟨2859355907, 2863021814, 8617399995, 8629031963, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 229120 := by decide +kernel

def plan : Schedule 2859355907 2863021814 8617399995 8629031963 :=
  .leaf slice bounds.1

end Direct300.S0741
