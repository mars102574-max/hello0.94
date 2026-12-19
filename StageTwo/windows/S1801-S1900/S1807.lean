import Direct300.Schedule

namespace Direct300.S1807

def slice : Slice := ⟨6677302035, 6680822362, 21025073010, 21036718022, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220021 := by decide +kernel

def plan : Schedule 6677302035 6680822362 21025073010 21036718022 :=
  .leaf slice bounds.1

end Direct300.S1807
