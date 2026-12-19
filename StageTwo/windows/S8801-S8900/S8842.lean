import Direct300.Schedule

namespace Direct300.S8842

def slice : Slice := ⟨30368380815, 30371661751, 102942974981, 102954618929, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205059 := by decide +kernel

def plan : Schedule 30368380815 30371661751 102942974981 102954618929 :=
  .leaf slice bounds.1

end Direct300.S8842
