import Direct300.Schedule

namespace Direct300.S4928

def slice : Slice := ⟨17379252735, 17382617893, 57368557006, 57380200955, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210323 := by decide +kernel

def plan : Schedule 17379252735 17382617893 57368557006 57380200955 :=
  .leaf slice bounds.1

end Direct300.S4928
