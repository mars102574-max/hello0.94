import Direct300.Schedule

namespace Direct300.S8928

def slice : Slice := ⟨30650483451, 30653763028, 103944354628, 103955998579, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204974 := by decide +kernel

def plan : Schedule 30650483451 30653763028 103944354628 103955998579 :=
  .leaf slice bounds.1

end Direct300.S8928
