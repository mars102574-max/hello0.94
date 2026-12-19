import Direct300.Schedule

namespace Direct300.S8847

def slice : Slice := ⟨30384785338, 30388066195, 103001194728, 103012838677, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205054 := by decide +kernel

def plan : Schedule 30384785338 30388066195 103001194728 103012838677 :=
  .leaf slice bounds.1

end Direct300.S8847
