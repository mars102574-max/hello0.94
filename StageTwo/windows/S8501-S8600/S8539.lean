import Direct300.Schedule

namespace Direct300.S8539

def slice : Slice := ⟨29373515763, 29376801608, 99414858308, 99426502261, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205366 := by decide +kernel

def plan : Schedule 29373515763 29376801608 99414858308 99426502261 :=
  .leaf slice bounds.1

end Direct300.S8539
