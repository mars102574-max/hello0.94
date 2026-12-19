import Direct300.Schedule

namespace Direct300.S2877

def slice : Slice := ⟨10401465145, 10404911983, 33485233100, 33496878111, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215428 := by decide +kernel

def plan : Schedule 10401465145 10404911983 33485233100 33496878111 :=
  .leaf slice bounds.1

end Direct300.S2877
