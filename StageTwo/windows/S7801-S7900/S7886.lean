import Direct300.Schedule

namespace Direct300.S7886

def slice : Slice := ⟨27224233026, 27227530122, 91811359347, 91823003299, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206069 := by decide +kernel

def plan : Schedule 27224233026 27227530122 91811359347 91823003299 :=
  .leaf slice bounds.1

end Direct300.S7886
