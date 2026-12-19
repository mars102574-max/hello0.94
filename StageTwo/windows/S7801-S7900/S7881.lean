import Direct300.Schedule

namespace Direct300.S7881

def slice : Slice := ⟨27207747278, 27211044463, 91753139602, 91764783550, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206075 := by decide +kernel

def plan : Schedule 27207747278 27211044463 91753139602 91764783550 :=
  .leaf slice bounds.1

end Direct300.S7881
