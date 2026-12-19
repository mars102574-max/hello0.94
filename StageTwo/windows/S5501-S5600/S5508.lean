import Direct300.Schedule

namespace Direct300.S5508

def slice : Slice := ⟨19326214024, 19329562827, 64122047660, 64133691609, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209301 := by decide +kernel

def plan : Schedule 19326214024 19329562827 64122047660 64133691609 :=
  .leaf slice bounds.1

end Direct300.S5508
