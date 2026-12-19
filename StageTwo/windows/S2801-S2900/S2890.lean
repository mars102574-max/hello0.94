import Direct300.Schedule

namespace Direct300.S2890

def slice : Slice := ⟨10446269846, 10449715986, 33636618223, 33648263232, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215384 := by decide +kernel

def plan : Schedule 10446269846 10449715986 33636618223 33648263232 :=
  .leaf slice bounds.1

end Direct300.S2890
