import Direct300.Schedule

namespace Direct300.S9106

def slice : Slice := ⟨31234002058, 31237278865, 106016977622, 106028621573, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204801 := by decide +kernel

def plan : Schedule 31234002058 31237278865 106016977622 106028621573 :=
  .leaf slice bounds.1

end Direct300.S9106
