import Direct300.Schedule

namespace Direct300.S9323

def slice : Slice := ⟨31944711314, 31947984822, 108543714643, 108555358592, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204595 := by decide +kernel

def plan : Schedule 31944711314 31947984822 108543714643 108555358592 :=
  .leaf slice bounds.1

end Direct300.S9323
