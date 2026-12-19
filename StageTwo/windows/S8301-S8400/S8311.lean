import Direct300.Schedule

namespace Direct300.S8311

def slice : Slice := ⟨28623908091, 28627197755, 96760037844, 96771681796, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205604 := by decide +kernel

def plan : Schedule 28623908091 28627197755 96760037844 96771681796 :=
  .leaf slice bounds.1

end Direct300.S8311
