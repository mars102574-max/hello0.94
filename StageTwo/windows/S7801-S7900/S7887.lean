import Direct300.Schedule

namespace Direct300.S7887

def slice : Slice := ⟨27227530122, 27230827199, 91823003299, 91834647247, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206068 := by decide +kernel

def plan : Schedule 27227530122 27230827199 91823003299 91834647247 :=
  .leaf slice bounds.1

end Direct300.S7887
