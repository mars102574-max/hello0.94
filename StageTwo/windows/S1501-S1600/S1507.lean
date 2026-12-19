import Direct300.Schedule

namespace Direct300.S1507

def slice : Slice := ⟨5616906347, 5620456200, 17531570183, 17543215192, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221866 := by decide +kernel

def plan : Schedule 5616906347 5620456200 17531570183 17543215192 :=
  .leaf slice bounds.1

end Direct300.S1507
