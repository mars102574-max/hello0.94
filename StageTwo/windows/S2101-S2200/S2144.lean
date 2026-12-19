import Direct300.Schedule

namespace Direct300.S2144

def slice : Slice := ⟨7858909818, 7862402769, 24949441191, 24961086200, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218310 := by decide +kernel

def plan : Schedule 7858909818 7862402769 24949441191 24961086200 :=
  .leaf slice bounds.1

end Direct300.S2144
