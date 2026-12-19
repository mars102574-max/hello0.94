import Direct300.Schedule

namespace Direct300.S4747

def slice : Slice := ⟨16769658900, 16773029593, 55261002162, 55272646113, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210669 := by decide +kernel

def plan : Schedule 16769658900 16773029593 55261002162 55272646113 :=
  .leaf slice bounds.1

end Direct300.S4747
