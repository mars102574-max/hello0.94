import Direct300.Schedule

namespace Direct300.S8404

def slice : Slice := ⟨28929774367, 28933062459, 97842925141, 97854569090, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205506 := by decide +kernel

def plan : Schedule 28929774367 28933062459 97842925141 97854569090 :=
  .leaf slice bounds.1

end Direct300.S8404
