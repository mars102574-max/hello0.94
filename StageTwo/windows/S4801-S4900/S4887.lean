import Direct300.Schedule

namespace Direct300.S4887

def slice : Slice := ⟨17241255394, 17244621786, 56891155080, 56902799030, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210400 := by decide +kernel

def plan : Schedule 17241255394 17244621786 56891155080 56902799030 :=
  .leaf slice bounds.1

end Direct300.S4887
