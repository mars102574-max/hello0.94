import Direct300.Schedule

namespace Direct300.S1725

def slice : Slice := ⟨6388326322, 6391854156, 20070182239, 20081827250, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220490 := by decide +kernel

def plan : Schedule 6388326322 6391854156 20070182239 20081827250 :=
  .leaf slice bounds.1

end Direct300.S1725
