import windows.«S4101-S4200».S4101
import windows.«S4101-S4200».S4102
import windows.«S4101-S4200».S4103
import windows.«S4101-S4200».S4104
import windows.«S4101-S4200».S4105
import windows.«S4101-S4200».S4106
import windows.«S4101-S4200».S4107
import windows.«S4101-S4200».S4108
import windows.«S4101-S4200».S4109
import windows.«S4101-S4200».S4110
import windows.«S4101-S4200».S4111
import windows.«S4101-S4200».S4112
import windows.«S4101-S4200».S4113
import windows.«S4101-S4200».S4114
import windows.«S4101-S4200».S4115
import windows.«S4101-S4200».S4116
import windows.«S4101-S4200».S4117
import windows.«S4101-S4200».S4118
import windows.«S4101-S4200».S4119
import windows.«S4101-S4200».S4120
import windows.«S4101-S4200».S4121
import windows.«S4101-S4200».S4122
import windows.«S4101-S4200».S4123
import windows.«S4101-S4200».S4124
import windows.«S4101-S4200».S4125
import windows.«S4101-S4200».S4126
import windows.«S4101-S4200».S4127
import windows.«S4101-S4200».S4128
import windows.«S4101-S4200».S4129
import windows.«S4101-S4200».S4130
import windows.«S4101-S4200».S4131
import windows.«S4101-S4200».S4132
import windows.«S4101-S4200».S4133
import windows.«S4101-S4200».S4134
import windows.«S4101-S4200».S4135
import windows.«S4101-S4200».S4136
import windows.«S4101-S4200».S4137
import windows.«S4101-S4200».S4138
import windows.«S4101-S4200».S4139
import windows.«S4101-S4200».S4140
import windows.«S4101-S4200».S4141
import windows.«S4101-S4200».S4142
import windows.«S4101-S4200».S4143
import windows.«S4101-S4200».S4144
import windows.«S4101-S4200».S4145
import windows.«S4101-S4200».S4146
import windows.«S4101-S4200».S4147
import windows.«S4101-S4200».S4148
import windows.«S4101-S4200».S4149
import windows.«S4101-S4200».S4150
import windows.«S4101-S4200».S4151
import windows.«S4101-S4200».S4152
import windows.«S4101-S4200».S4153
import windows.«S4101-S4200».S4154
import windows.«S4101-S4200».S4155
import windows.«S4101-S4200».S4156
import windows.«S4101-S4200».S4157
import windows.«S4101-S4200».S4158
import windows.«S4101-S4200».S4159
import windows.«S4101-S4200».S4160
import windows.«S4101-S4200».S4161
import windows.«S4101-S4200».S4162
import windows.«S4101-S4200».S4163
import windows.«S4101-S4200».S4164
import windows.«S4101-S4200».S4165
import windows.«S4101-S4200».S4166
import windows.«S4101-S4200».S4167
import windows.«S4101-S4200».S4168
import windows.«S4101-S4200».S4169
import windows.«S4101-S4200».S4170
import windows.«S4101-S4200».S4171
import windows.«S4101-S4200».S4172
import windows.«S4101-S4200».S4173
import windows.«S4101-S4200».S4174
import windows.«S4101-S4200».S4175
import windows.«S4101-S4200».S4176
import windows.«S4101-S4200».S4177
import windows.«S4101-S4200».S4178
import windows.«S4101-S4200».S4179
import windows.«S4101-S4200».S4180
import windows.«S4101-S4200».S4181
import windows.«S4101-S4200».S4182
import windows.«S4101-S4200».S4183
import windows.«S4101-S4200».S4184
import windows.«S4101-S4200».S4185
import windows.«S4101-S4200».S4186
import windows.«S4101-S4200».S4187
import windows.«S4101-S4200».S4188
import windows.«S4101-S4200».S4189
import windows.«S4101-S4200».S4190
import windows.«S4101-S4200».S4191
import windows.«S4101-S4200».S4192
import windows.«S4101-S4200».S4193
import windows.«S4101-S4200».S4194
import windows.«S4101-S4200».S4195
import windows.«S4101-S4200».S4196
import windows.«S4101-S4200».S4197
import windows.«S4101-S4200».S4198
import windows.«S4101-S4200».S4199
import windows.«S4101-S4200».S4200

namespace Direct300.Proof.G42
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block18 : Solved Direct300.G42.b18 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S4101.solved
              (Solved.join S4102.solved S4103.solved))
            (Solved.join
              S4104.solved
              (Solved.join S4105.solved S4106.solved)))
          (Solved.join
            (Solved.join
              S4107.solved
              (Solved.join S4108.solved S4109.solved))
            (Solved.join
              S4110.solved
              (Solved.join S4111.solved S4112.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S4113.solved
              (Solved.join S4114.solved S4115.solved))
            (Solved.join
              S4116.solved
              (Solved.join S4117.solved S4118.solved)))
          (Solved.join
            (Solved.join
              S4119.solved
              (Solved.join S4120.solved S4121.solved))
            (Solved.join
              (Solved.join S4122.solved S4123.solved)
              (Solved.join S4124.solved S4125.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S4126.solved
              (Solved.join S4127.solved S4128.solved))
            (Solved.join
              S4129.solved
              (Solved.join S4130.solved S4131.solved)))
          (Solved.join
            (Solved.join
              S4132.solved
              (Solved.join S4133.solved S4134.solved))
            (Solved.join
              S4135.solved
              (Solved.join S4136.solved S4137.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S4138.solved
              (Solved.join S4139.solved S4140.solved))
            (Solved.join
              S4141.solved
              (Solved.join S4142.solved S4143.solved)))
          (Solved.join
            (Solved.join
              S4144.solved
              (Solved.join S4145.solved S4146.solved))
            (Solved.join
              (Solved.join S4147.solved S4148.solved)
              (Solved.join S4149.solved S4150.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S4151.solved
              (Solved.join S4152.solved S4153.solved))
            (Solved.join
              S4154.solved
              (Solved.join S4155.solved S4156.solved)))
          (Solved.join
            (Solved.join
              S4157.solved
              (Solved.join S4158.solved S4159.solved))
            (Solved.join
              S4160.solved
              (Solved.join S4161.solved S4162.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S4163.solved
              (Solved.join S4164.solved S4165.solved))
            (Solved.join
              S4166.solved
              (Solved.join S4167.solved S4168.solved)))
          (Solved.join
            (Solved.join
              S4169.solved
              (Solved.join S4170.solved S4171.solved))
            (Solved.join
              (Solved.join S4172.solved S4173.solved)
              (Solved.join S4174.solved S4175.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S4176.solved
              (Solved.join S4177.solved S4178.solved))
            (Solved.join
              S4179.solved
              (Solved.join S4180.solved S4181.solved)))
          (Solved.join
            (Solved.join
              S4182.solved
              (Solved.join S4183.solved S4184.solved))
            (Solved.join
              S4185.solved
              (Solved.join S4186.solved S4187.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S4188.solved
              (Solved.join S4189.solved S4190.solved))
            (Solved.join
              S4191.solved
              (Solved.join S4192.solved S4193.solved)))
          (Solved.join
            (Solved.join
              S4194.solved
              (Solved.join S4195.solved S4196.solved))
            (Solved.join
              (Solved.join S4197.solved S4198.solved)
              (Solved.join S4199.solved S4200.solved)))))))

def block18_pages : Pages block18.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S4101.body_pages
              (Pages.join S4102.body_pages S4103.body_pages))
            (Pages.join
              S4104.body_pages
              (Pages.join S4105.body_pages S4106.body_pages)))
          (Pages.join
            (Pages.join
              S4107.body_pages
              (Pages.join S4108.body_pages S4109.body_pages))
            (Pages.join
              S4110.body_pages
              (Pages.join S4111.body_pages S4112.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S4113.body_pages
              (Pages.join S4114.body_pages S4115.body_pages))
            (Pages.join
              S4116.body_pages
              (Pages.join S4117.body_pages S4118.body_pages)))
          (Pages.join
            (Pages.join
              S4119.body_pages
              (Pages.join S4120.body_pages S4121.body_pages))
            (Pages.join
              (Pages.join S4122.body_pages S4123.body_pages)
              (Pages.join S4124.body_pages S4125.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S4126.body_pages
              (Pages.join S4127.body_pages S4128.body_pages))
            (Pages.join
              S4129.body_pages
              (Pages.join S4130.body_pages S4131.body_pages)))
          (Pages.join
            (Pages.join
              S4132.body_pages
              (Pages.join S4133.body_pages S4134.body_pages))
            (Pages.join
              S4135.body_pages
              (Pages.join S4136.body_pages S4137.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S4138.body_pages
              (Pages.join S4139.body_pages S4140.body_pages))
            (Pages.join
              S4141.body_pages
              (Pages.join S4142.body_pages S4143.body_pages)))
          (Pages.join
            (Pages.join
              S4144.body_pages
              (Pages.join S4145.body_pages S4146.body_pages))
            (Pages.join
              (Pages.join S4147.body_pages S4148.body_pages)
              (Pages.join S4149.body_pages S4150.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S4151.body_pages
              (Pages.join S4152.body_pages S4153.body_pages))
            (Pages.join
              S4154.body_pages
              (Pages.join S4155.body_pages S4156.body_pages)))
          (Pages.join
            (Pages.join
              S4157.body_pages
              (Pages.join S4158.body_pages S4159.body_pages))
            (Pages.join
              S4160.body_pages
              (Pages.join S4161.body_pages S4162.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S4163.body_pages
              (Pages.join S4164.body_pages S4165.body_pages))
            (Pages.join
              S4166.body_pages
              (Pages.join S4167.body_pages S4168.body_pages)))
          (Pages.join
            (Pages.join
              S4169.body_pages
              (Pages.join S4170.body_pages S4171.body_pages))
            (Pages.join
              (Pages.join S4172.body_pages S4173.body_pages)
              (Pages.join S4174.body_pages S4175.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S4176.body_pages
              (Pages.join S4177.body_pages S4178.body_pages))
            (Pages.join
              S4179.body_pages
              (Pages.join S4180.body_pages S4181.body_pages)))
          (Pages.join
            (Pages.join
              S4182.body_pages
              (Pages.join S4183.body_pages S4184.body_pages))
            (Pages.join
              S4185.body_pages
              (Pages.join S4186.body_pages S4187.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S4188.body_pages
              (Pages.join S4189.body_pages S4190.body_pages))
            (Pages.join
              S4191.body_pages
              (Pages.join S4192.body_pages S4193.body_pages)))
          (Pages.join
            (Pages.join
              S4194.body_pages
              (Pages.join S4195.body_pages S4196.body_pages))
            (Pages.join
              (Pages.join S4197.body_pages S4198.body_pages)
              (Pages.join S4199.body_pages S4200.body_pages)))))))

end Direct300.Proof.G42
