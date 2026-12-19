import Direct300.Schedule

namespace Direct300.S0562

def slice : Slice := ⟨2198978208, 2202693008, 6535277434, 6546909403, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232175 := by decide +kernel

def plan : Schedule 2198978208 2202693008 6535277434 6546909403 :=
  .leaf slice bounds.1

end Direct300.S0562
