import Direct300.Schedule

namespace Direct300.S4094

def slice : Slice := ⟨14561488156, 14564881225, 47657209575, 47668854584, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212067 := by decide +kernel

def plan : Schedule 14561488156 14564881225 47657209575 47668854584 :=
  .leaf slice bounds.1

end Direct300.S4094
