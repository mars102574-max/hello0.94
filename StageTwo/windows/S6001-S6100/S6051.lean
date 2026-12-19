import Direct300.Schedule

namespace Direct300.S6051

def slice : Slice := ⟨21140838418, 21144173522, 70444712190, 70456356139, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208444 := by decide +kernel

def plan : Schedule 21140838418 21144173522 70444712190 70456356139 :=
  .leaf slice bounds.1

end Direct300.S6051
