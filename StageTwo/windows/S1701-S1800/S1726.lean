import Direct300.Schedule

namespace Direct300.S1726

def slice : Slice := ⟨6391854156, 6395381895, 20081827250, 20093472256, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 220484 := by decide +kernel

def plan : Schedule 6391854156 6395381895 20081827250 20093472256 :=
  .leaf slice bounds.1

end Direct300.S1726
